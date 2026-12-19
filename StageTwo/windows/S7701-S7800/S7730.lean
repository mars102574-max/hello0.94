import Direct300.Schedule

namespace Direct300.S7730

def slice : Slice := ⟨26709664147, 26712964080, 89994903241, 90006547190, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206246 := by decide +kernel

def plan : Schedule 26709664147 26712964080 89994903241 90006547190 :=
  .leaf slice bounds.1

end Direct300.S7730
