import Direct300.Schedule

namespace Direct300.S8894

def slice : Slice := ⟨30538968475, 30542248588, 103548460348, 103560104299, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205008 := by decide +kernel

def plan : Schedule 30538968475 30542248588 103548460348 103560104299 :=
  .leaf slice bounds.1

end Direct300.S8894
