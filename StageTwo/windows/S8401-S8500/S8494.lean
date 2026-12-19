import Direct300.Schedule

namespace Direct300.S8494

def slice : Slice := ⟨29225635651, 29228922240, 98890880586, 98902524534, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205412 := by decide +kernel

def plan : Schedule 29225635651 29228922240 98890880586 98902524534 :=
  .leaf slice bounds.1

end Direct300.S8494
