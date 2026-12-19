import Direct300.Schedule

namespace Direct300.S5840

def slice : Slice := ⟨20436588161, 20439928424, 67987838864, 67999482814, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208767 := by decide +kernel

def plan : Schedule 20436588161 20439928424 67987838864 67999482814 :=
  .leaf slice bounds.1

end Direct300.S5840
