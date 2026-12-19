import Direct300.Schedule

namespace Direct300.S0551

def slice : Slice := ⟨2158094211, 2161812555, 6407325768, 6418957736, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 232397 := by decide +kernel

def plan : Schedule 2158094211 2161812555 6407325768 6418957736 :=
  .leaf slice bounds.1

end Direct300.S0551
