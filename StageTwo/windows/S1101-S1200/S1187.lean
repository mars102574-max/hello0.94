import Direct300.Schedule

namespace Direct300.S1187

def slice : Slice := ⟨4474905138, 4478490540, 13805258444, 13816890414, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224088 := by decide +kernel

def plan : Schedule 4474905138 4478490540 13805258444 13816890414 :=
  .leaf slice bounds.1

end Direct300.S1187
