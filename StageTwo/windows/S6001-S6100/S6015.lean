import Direct300.Schedule

namespace Direct300.S6015

def slice : Slice := ⟨21020758664, 21024094634, 70025530011, 70037173959, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208499 := by decide +kernel

def plan : Schedule 21020758664 21024094634 70025530011 70037173959 :=
  .leaf slice bounds.1

end Direct300.S6015
