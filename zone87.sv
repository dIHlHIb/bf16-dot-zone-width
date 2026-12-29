// BF16 a*b + c*d + FP32 e. Combinational example.
// AI-written, no human review. See PROOF.md for arithmetic assumptions.
// mode 0..4 = RNE RTZ RDN RUP RMM. Output {FP32,NV,DZ,OF,UF,NX}.
// Change FIRST_CAP only to inject a fault during replay.
module zone87 #(parameter [8:0] FIRST_CAP = 9'd35) (
    input wire [15:0] a,b,c,d,
    input wire [31:0] e,
    input wire [2:0] mode,
    output reg [36:0] result
);
    // Each item packs n=E+251, sign, and a 25-bit unsigned coefficient.
    function automatic [8:0] offset(input [7:0] f);
        offset = (f == 0) ? 9'd0 : {1'b0,f}-9'd1;
    endfunction
    function automatic [34:0] multiply(input [15:0] f, input [15:0] g);
        reg [7:0] m, n;
        reg [15:0] v;
        begin
            m = {|f[14:7],f[6:0]};
            n = {|g[14:7],g[6:0]};
            v = m*n;
            multiply = {v == 0 ? 9'd0 : offset(f[14:7])+offset(g[14:7]),
                        f[15]^g[15],v,9'b0};
        end
    endfunction
    wire [34:0] ab = multiply(a,b);
    wire [34:0] cd = multiply(c,d);
    wire [34:0] acc = {e[30:0]==0 ? 9'd0 : 9'd126+offset(e[30:23]),
                       e[31],1'b0,|e[30:23],e[22:0]};
    function automatic [9:0] key(input [34:0] item);
        key = {item[34:26], |item[24:0]};
    endfunction
    wire [34:0] hi = key(ab)>=key(cd) ? ab : cd;
    wire [34:0] lo = key(ab)>=key(cd) ? cd : ab;
    wire [34:0] x = key(hi)>=key(acc) ? hi : acc;
    wire [34:0] z = key(lo)>=key(acc) ? acc : lo;
    wire [34:0] y = key(hi)<key(acc) ? hi : (key(lo)>=key(acc) ? lo : acc);
    wire [8:0] u = x[34:26]-y[34:26];
    wire [8:0] v = y[34:26]-z[34:26];
    wire [8:0] cut1 = u>FIRST_CAP ? FIRST_CAP : u;
    wire [8:0] cut2 = cut1+v>60 ? 9'd60 : cut1+v;
    function automatic [87:0] place(input [34:0] item, input [8:0] dist_in);
        reg [87:0] m;
        begin
            m = {63'b0,item[24:0]} << (9'd60-dist_in);
            place = item[25] ? -m : m;
        end
    endfunction
    wire [87:0] total = place(x,0)+place(y,cut1)+place(z,cut2);
    wire negative = total[87];
    wire [87:0] absolute = negative ? -total : total;
    wire [86:0] mag = absolute[86:0];
    // Decode. The middle anchor is redundant (Decode.lean).
    wire lower = !(|mag[86:25]) && (x[34:26]-z[34:26]>60);
    wire signed [11:0] origin = lower ?
        $signed({3'b0,z[34:26]})-12'sd275 :
        $signed({3'b0,x[34:26]})-12'sd335;
    integer j;
    reg [6:0] index;
    always @* begin
        index = 0;
        for (j=0;j<87;j=j+1)
            if (mag[j]) index = j[6:0];
    end
    wire signed [11:0] top = origin+$signed({5'b0,index});
    wire [86:0] norm = mag << (7'd86-index);
    wire sub = top < -12'sd126;
    wire [11:0] shift = sub ? (-12'sd126-top) : 12'd0;
    wire [86:0] aligned = norm >> shift;
    wire sticky = norm != ({aligned[86:62],62'b0} << shift);
    wire away = (negative && mode==2) || (!negative && mode==3);
    function automatic inc(input [2:0] rm, input outward,odd,g,s);
        inc = (rm==0 && g && (odd || s)) || (rm==4 && g) || (outward && (g || s));
    endfunction
    wire increment = inc(mode,away,aligned[63],aligned[62],sticky);
    wire carry = (&norm[86:63]) &&
                 inc(mode,away,norm[63],norm[62],|norm[61:0]);
    wire overflow = top>12'sd127 || (top==12'sd127 && carry);
    wire nx = aligned[62] || sticky;
    wire uf = sub && nx && !(top == -12'sd127 && carry);
    wire [7:0] ef = sub ? 0 : top[7:0]+8'd127;
    wire [30:0] rounded = {ef,aligned[85:63]}+{{30{1'b0}},increment};
    wire zero_sign = (a[14:0]==0 || b[14:0]==0) &&
                     (c[14:0]==0 || d[14:0]==0) && e[30:0]==0 &&
                     ab[25]==cd[25] && ab[25]==acc[25] ? acc[25] : mode==2;

    // Local nonfinite convention, independent of the finite theorem.
    function automatic nan16(input [15:0] f);
        nan16 = &f[14:7] && |f[6:0];
    endfunction
    function automatic inf16(input [15:0] f);
        inf16 = f[14:0]==15'h7f80;
    endfunction
    wire enan = &e[30:23] && |e[22:0];
    wire nan = nan16(a)||nan16(b)||nan16(c)||nan16(d)||enan;
    wire invalid = (nan16(a)&&!a[6])||(nan16(b)&&!b[6])||
                   (nan16(c)&&!c[6])||(nan16(d)&&!d[6])||(enan&&!e[22])||
                   (inf16(a)&&b[14:0]==0)||(inf16(b)&&a[14:0]==0)||
                   (inf16(c)&&d[14:0]==0)||(inf16(d)&&c[14:0]==0);
    wire [2:0] infs = {inf16(a)||inf16(b),inf16(c)||inf16(d),e[30:0]==31'h7f800000};
    wire [2:0] signs = {ab[25],cd[25],e[31]};
    wire plus_inf = |(infs & ~signs);
    wire minus_inf = |(infs & signs);
    always @* begin
        if (invalid || nan || (plus_inf && minus_inf))
            result = {32'h7fc00000,invalid || (!nan && plus_inf && minus_inf),4'd0};
        else if (plus_inf || minus_inf)
            result = {minus_inf,31'h7f800000,5'd0};
        else if (mag==0)
            result = {zero_sign,36'd0};
        else if (overflow)
            result = {negative,(mode==0 || mode==4 || away) ? 31'h7f800000 : 31'h7f7fffff,5'd5};
        else
            result = {negative,rounded,3'b0,uf,nx};
    end
endmodule
