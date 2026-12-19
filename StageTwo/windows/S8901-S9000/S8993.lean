import Direct300.Schedule

namespace Direct300.S8993

def slice : Slice := ⟨30863623297, 30866901855, 104701211341, 104712855290, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204910 := by decide +kernel

def plan : Schedule 30863623297 30866901855 104701211341 104712855290 :=
  .leaf slice bounds.1

end Direct300.S8993
