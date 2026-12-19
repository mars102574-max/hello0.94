import Direct300.Schedule

namespace Direct300.S8734

def slice : Slice := ⟨30013945704, 30017228369, 101685428443, 101697072394, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205167 := by decide +kernel

def plan : Schedule 30013945704 30017228369 101685428443 101697072394 :=
  .leaf slice bounds.1

end Direct300.S8734
