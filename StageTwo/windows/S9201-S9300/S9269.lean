import Direct300.Schedule

namespace Direct300.S9269

def slice : Slice := ⟨31767919549, 31771193870, 107914941377, 107926585326, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204646 := by decide +kernel

def plan : Schedule 31767919549 31771193870 107914941377 107926585326 :=
  .leaf slice bounds.1

end Direct300.S9269
