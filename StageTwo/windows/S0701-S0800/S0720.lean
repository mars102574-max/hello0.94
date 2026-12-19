import Direct300.Schedule

namespace Direct300.S0720

def slice : Slice := ⟨2782316850, 2785987783, 8373128634, 8384760604, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 229434 := by decide +kernel

def plan : Schedule 2782316850 2785987783 8373128634 8384760604 :=
  .leaf slice bounds.1

end Direct300.S0720
