import Direct300.Schedule

namespace Direct300.S0268

def slice : Slice := ⟨1088012517, 1091874287, 3111686612, 3123346880, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 241361 := by decide +kernel

def plan : Schedule 1088012517 1091874287 3111686612 3123346880 :=
  .leaf slice bounds.1

end Direct300.S0268
