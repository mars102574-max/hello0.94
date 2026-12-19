import Direct300.Schedule

namespace Direct300.S7229

def slice : Slice := ⟨25054029100, 25057338585, 84161284587, 84172928538, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206843 := by decide +kernel

def plan : Schedule 25054029100 25057338585 84161284587 84172928538 :=
  .leaf slice bounds.1

end Direct300.S7229
