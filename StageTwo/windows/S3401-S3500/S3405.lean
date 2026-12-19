import Direct300.Schedule

namespace Direct300.S3405

def slice : Slice := ⟨12214365278, 12217786228, 39633798078, 39645443090, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213810 := by decide +kernel

def plan : Schedule 12214365278 12217786228 39633798078 39645443090 :=
  .leaf slice bounds.1

end Direct300.S3405
