import Direct300.Schedule

namespace Direct300.S2607

def slice : Slice := ⟨9468780092, 9472242250, 30341080554, 30352725567, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 216385 := by decide +kernel

def plan : Schedule 9468780092 9472242250 30341080554 30352725567 :=
  .leaf slice bounds.1

end Direct300.S2607
