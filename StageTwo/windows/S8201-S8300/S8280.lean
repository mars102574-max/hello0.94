import Direct300.Schedule

namespace Direct300.S8280

def slice : Slice := ⟨28521920079, 28525210271, 96399075412, 96410719363, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205637 := by decide +kernel

def plan : Schedule 28521920079 28525210271 96399075412 96410719363 :=
  .leaf slice bounds.1

end Direct300.S8280
