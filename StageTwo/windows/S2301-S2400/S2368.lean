import Direct300.Schedule

namespace Direct300.S2368

def slice : Slice := ⟨8639546687, 8643023921, 27557923303, 27569568312, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217328 := by decide +kernel

def plan : Schedule 8639546687 8643023921 27557923303 27569568312 :=
  .leaf slice bounds.1

end Direct300.S2368
