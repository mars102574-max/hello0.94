import Direct300.Schedule

namespace Direct300.S8978

def slice : Slice := ⟨30814443050, 30817721843, 104526552099, 104538196050, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204925 := by decide +kernel

def plan : Schedule 30814443050 30817721843 104526552099 104538196050 :=
  .leaf slice bounds.1

end Direct300.S8978
