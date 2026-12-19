import Direct300.Schedule

namespace Direct300.S2888

def slice : Slice := ⟨10439377405, 10442823652, 33613328204, 33624973212, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215391 := by decide +kernel

def plan : Schedule 10439377405 10442823652 33613328204 33624973212 :=
  .leaf slice bounds.1

end Direct300.S2888
