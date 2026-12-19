import Direct300.Schedule

namespace Direct300.S1944

def slice : Slice := ⟨7158777049, 7162285625, 22620439304, 22632084312, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219286 := by decide +kernel

def plan : Schedule 7158777049 7162285625 22620439304 22632084312 :=
  .leaf slice bounds.1

end Direct300.S1944
