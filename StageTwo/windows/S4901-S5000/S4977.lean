import Direct300.Schedule

namespace Direct300.S4977

def slice : Slice := ⟨17544110338, 17547474035, 57939110528, 57950754478, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210232 := by decide +kernel

def plan : Schedule 17544110338 17547474035 57939110528 57950754478 :=
  .leaf slice bounds.1

end Direct300.S4977
