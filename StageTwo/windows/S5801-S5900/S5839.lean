import Direct300.Schedule

namespace Direct300.S5839

def slice : Slice := ⟨20433247874, 20436588161, 67976194916, 67987838864, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208768 := by decide +kernel

def plan : Schedule 20433247874 20436588161 67976194916 67987838864 :=
  .leaf slice bounds.1

end Direct300.S5839
