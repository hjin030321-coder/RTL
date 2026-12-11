; An arbitrary binary function can distinguish (a,b) from (b,a).
(set-logic QF_UFBV)
(declare-fun shared_mul_8 ((_ BitVec 8) (_ BitVec 8)) (_ BitVec 8))
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(assert (distinct (shared_mul_8 a b) (shared_mul_8 b a)))
(check-sat)
