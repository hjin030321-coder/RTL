module dot(input [7:0] a, b, c, output [7:0] y);
    wire [3:0] sum = b + c;
    assign y = a * sum;
endmodule
