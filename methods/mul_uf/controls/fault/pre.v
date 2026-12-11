module demo(input [3:0] a,b,c,input s,output [7:0] y); assign y = s ? (a*b) : (a*c); endmodule
