import Direct300.Schedule

namespace Direct300.S5247

def slice : Slice := ⟨18451252371, 18454608291, 61082976865, 61094620817, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209745 := by decide +kernel

def plan : Schedule 18451252371 18454608291 61082976865 61094620817 :=
  .leaf slice bounds.1

end Direct300.S5247
