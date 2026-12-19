import Direct300.Schedule

namespace Direct300.S7991

def slice : Slice := ⟨27570330291, 27573625511, 93033974036, 93045617987, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205952 := by decide +kernel

def plan : Schedule 27570330291 27573625511 93033974036 93045617987 :=
  .leaf slice bounds.1

end Direct300.S7991
