import Direct300.Schedule

namespace Direct300.S8735

def slice : Slice := ⟨30017228369, 30020511017, 101697072394, 101708716341, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205166 := by decide +kernel

def plan : Schedule 30017228369 30020511017 101697072394 101708716341 :=
  .leaf slice bounds.1

end Direct300.S8735
