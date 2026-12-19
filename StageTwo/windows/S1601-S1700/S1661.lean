import Direct300.Schedule

namespace Direct300.S1661

def slice : Slice := ⟨6162346940, 6165880908, 19324901636, 19336546643, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220873 := by decide +kernel

def plan : Schedule 6162346940 6165880908 19324901636 19336546643 :=
  .leaf slice bounds.1

end Direct300.S1661
