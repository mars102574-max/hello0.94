import Direct300.Schedule

namespace Direct300.S8878

def slice : Slice := ⟨30486484526, 30489764892, 103362157159, 103373801110, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205023 := by decide +kernel

def plan : Schedule 30486484526 30489764892 103362157159 103373801110 :=
  .leaf slice bounds.1

end Direct300.S8878
