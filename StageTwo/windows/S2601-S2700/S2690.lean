import Direct300.Schedule

namespace Direct300.S2690

def slice : Slice := ⟨9755937658, 9759394929, 31307616337, 31319261347, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216080 := by decide +kernel

def plan : Schedule 9755937658 9759394929 31307616337 31319261347 :=
  .leaf slice bounds.1

end Direct300.S2690
