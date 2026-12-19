import Direct300.Schedule

namespace Direct300.S8679

def slice : Slice := ⟨29833374289, 29836657843, 101045011226, 101056655178, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205223 := by decide +kernel

def plan : Schedule 29833374289 29836657843 101045011226 101056655178 :=
  .leaf slice bounds.1

end Direct300.S8679
