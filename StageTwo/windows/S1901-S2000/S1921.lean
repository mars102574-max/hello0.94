import Direct300.Schedule

namespace Direct300.S1921

def slice : Slice := ⟨7078056944, 7081567429, 22352604088, 22364249097, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219406 := by decide +kernel

def plan : Schedule 7078056944 7081567429 22352604088 22364249097 :=
  .leaf slice bounds.1

end Direct300.S1921
