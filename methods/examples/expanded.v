module dot(input [7:0] a, b, c, output [7:0] y);
    assign y = a * b + a * c;
endmodule
