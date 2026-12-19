import Direct300.Schedule

namespace Direct300.S9353

def slice : Slice := ⟨32042910032, 32046183091, 108893033125, 108904677076, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204567 := by decide +kernel

def plan : Schedule 32042910032 32046183091 108893033125 108904677076 :=
  .leaf slice bounds.1

end Direct300.S9353
