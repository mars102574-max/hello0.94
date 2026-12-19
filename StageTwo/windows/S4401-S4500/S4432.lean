import Direct300.Schedule

namespace Direct300.S4432

def slice : Slice := ⟨15706298557, 15709679452, 51593158102, 51604802049, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211306 := by decide +kernel

def plan : Schedule 15706298557 15709679452 51593158102 51604802049 :=
  .leaf slice bounds.1

end Direct300.S4432
