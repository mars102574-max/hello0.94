import Direct300.Schedule

namespace Direct300.S6306

def slice : Slice := ⟨21990524851, 21993853975, 73413919288, 73425563236, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208071 := by decide +kernel

def plan : Schedule 21990524851 21993853975 73413919288 73425563236 :=
  .leaf slice bounds.1

end Direct300.S6306
