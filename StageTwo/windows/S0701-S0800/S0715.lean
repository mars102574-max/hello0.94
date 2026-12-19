import Direct300.Schedule

namespace Direct300.S0715

def slice : Slice := ⟨2763958529, 2767630682, 8314968786, 8326600755, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229510 := by decide +kernel

def plan : Schedule 2763958529 2767630682 8314968786 8326600755 :=
  .leaf slice bounds.1

end Direct300.S0715
