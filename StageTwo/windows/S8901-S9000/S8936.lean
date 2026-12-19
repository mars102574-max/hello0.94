import Direct300.Schedule

namespace Direct300.S8936

def slice : Slice := ⟨30676719624, 30679999074, 104037506225, 104049150171, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 204966 := by decide +kernel

def plan : Schedule 30676719624 30679999074 104037506225 104049150171 :=
  .leaf slice bounds.1

end Direct300.S8936
