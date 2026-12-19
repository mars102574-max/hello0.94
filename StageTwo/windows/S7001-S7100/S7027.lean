import Direct300.Schedule

namespace Direct300.S7027

def slice : Slice := ⟨24385103569, 24388417110, 81809206807, 81820850757, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207097 := by decide +kernel

def plan : Schedule 24385103569 24388417110 81809206807 81820850757 :=
  .leaf slice bounds.1

end Direct300.S7027
