import Direct300.Schedule

namespace Direct300.S7644

def slice : Slice := ⟨26425800813, 26429102338, 88993523591, 89005167542, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206346 := by decide +kernel

def plan : Schedule 26425800813 26429102338 88993523591 89005167542 :=
  .leaf slice bounds.1

end Direct300.S7644
