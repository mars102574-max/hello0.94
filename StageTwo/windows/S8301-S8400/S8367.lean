import Direct300.Schedule

namespace Direct300.S8367

def slice : Slice := ⟨28808103132, 28811391847, 97412099012, 97423742961, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205545 := by decide +kernel

def plan : Schedule 28808103132 28811391847 97412099012 97423742961 :=
  .leaf slice bounds.1

end Direct300.S8367
