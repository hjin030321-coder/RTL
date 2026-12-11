; Can unsigned 8-bit products differ after swapping their arguments?
(set-logic QF_BV)
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 8))
(assert (distinct (bvmul a b) (bvmul b a)))
(check-sat)
