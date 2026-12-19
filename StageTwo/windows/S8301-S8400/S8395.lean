import Direct300.Schedule

namespace Direct300.S8395

def slice : Slice := ⟨28900180782, 28903469025, 97738129597, 97749773544, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205516 := by decide +kernel

def plan : Schedule 28900180782 28903469025 97738129597 97749773544 :=
  .leaf slice bounds.1

end Direct300.S8395
