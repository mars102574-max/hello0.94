import Direct300.Schedule

namespace Direct300.S0374

def slice : Slice := ⟨1493828844, 1497627248, 4347674839, 4359335107, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237401 := by decide +kernel

def plan : Schedule 1493828844 1497627248 4347674839 4359335107 :=
  .leaf slice bounds.1

end Direct300.S0374
