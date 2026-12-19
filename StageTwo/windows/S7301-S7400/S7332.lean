import Direct300.Schedule

namespace Direct300.S7332

def slice : Slice := ⟨25394802695, 25398110158, 85360611379, 85372255326, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206717 := by decide +kernel

def plan : Schedule 25394802695 25398110158 85360611379 85372255326 :=
  .leaf slice bounds.1

end Direct300.S7332
