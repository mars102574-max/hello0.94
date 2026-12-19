import Direct300.Schedule

namespace Direct300.S7908

def slice : Slice := ⟨27296764978, 27300061679, 92067526234, 92079170185, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206044 := by decide +kernel

def plan : Schedule 27296764978 27300061679 92067526234 92079170185 :=
  .leaf slice bounds.1

end Direct300.S7908
