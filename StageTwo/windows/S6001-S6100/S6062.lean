import Direct300.Schedule

namespace Direct300.S6062

def slice : Slice := ⟨21177523244, 21180858085, 70572795631, 70584439583, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208428 := by decide +kernel

def plan : Schedule 21177523244 21180858085 70572795631 70584439583 :=
  .leaf slice bounds.1

end Direct300.S6062
