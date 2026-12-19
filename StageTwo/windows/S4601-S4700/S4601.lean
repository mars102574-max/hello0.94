import Direct300.Schedule

namespace Direct300.S4601

def slice : Slice := ⟨16277199017, 16280574345, 53560985549, 53572629500, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210958 := by decide +kernel

def plan : Schedule 16277199017 16280574345 53560985549 53572629500 :=
  .leaf slice bounds.1

end Direct300.S4601
