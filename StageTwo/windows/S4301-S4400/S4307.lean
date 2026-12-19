import Direct300.Schedule

namespace Direct300.S4307

def slice : Slice := ⟨15283399284, 15286784757, 50137596584, 50149241593, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211593 := by decide +kernel

def plan : Schedule 15283399284 15286784757 50137596584 50149241593 :=
  .leaf slice bounds.1

end Direct300.S4307
