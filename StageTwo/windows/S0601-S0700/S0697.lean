import Direct300.Schedule

namespace Direct300.S0697

def slice : Slice := ⟨2697817485, 2701494109, 8105593331, 8117225300, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229789 := by decide +kernel

def plan : Schedule 2697817485 2701494109 8105593331 8117225300 :=
  .leaf slice bounds.1

end Direct300.S0697
