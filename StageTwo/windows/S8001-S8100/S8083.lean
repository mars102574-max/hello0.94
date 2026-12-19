import Direct300.Schedule

namespace Direct300.S8083

def slice : Slice := ⟨27873416566, 27876710164, 94105217381, 94116861330, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205850 := by decide +kernel

def plan : Schedule 27873416566 27876710164 94105217381 94116861330 :=
  .leaf slice bounds.1

end Direct300.S8083
