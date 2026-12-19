import Direct300.Schedule

namespace Direct300.S2826

def slice : Slice := ⟨10225604615, 10229054223, 32891337621, 32902982630, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215601 := by decide +kernel

def plan : Schedule 10225604615 10229054223 32891337621 32902982630 :=
  .leaf slice bounds.1

end Direct300.S2826
