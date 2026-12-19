import Direct300.Schedule

namespace Direct300.S6061

def slice : Slice := ⟨21174188380, 21177523244, 70561151683, 70572795631, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208429 := by decide +kernel

def plan : Schedule 21174188380 21177523244 70561151683 70572795631 :=
  .leaf slice bounds.1

end Direct300.S6061
