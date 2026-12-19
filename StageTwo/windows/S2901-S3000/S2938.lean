import Direct300.Schedule

namespace Direct300.S2938

def slice : Slice := ⟨10611624538, 10615068131, 34195578677, 34207223686, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215225 := by decide +kernel

def plan : Schedule 10611624538 10615068131 34195578677 34207223686 :=
  .leaf slice bounds.1

end Direct300.S2938
