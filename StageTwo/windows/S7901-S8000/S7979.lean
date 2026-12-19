import Direct300.Schedule

namespace Direct300.S7979

def slice : Slice := ⟨27530786269, 27534081702, 92894246643, 92905890593, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205965 := by decide +kernel

def plan : Schedule 27530786269 27534081702 92894246643 92905890593 :=
  .leaf slice bounds.1

end Direct300.S7979
