import Direct300.Schedule

namespace Direct300.S1644

def slice : Slice := ⟨6102254447, 6105790089, 19126936474, 19138581486, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 220978 := by decide +kernel

def plan : Schedule 6102254447 6105790089 19126936474 19138581486 :=
  .leaf slice bounds.1

end Direct300.S1644
