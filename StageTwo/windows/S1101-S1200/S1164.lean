import Direct300.Schedule

namespace Direct300.S1164

def slice : Slice := ⟨4392401726, 4395990403, 13537723143, 13549355113, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224293 := by decide +kernel

def plan : Schedule 4392401726 4395990403 13537723143 13549355113 :=
  .leaf slice bounds.1

end Direct300.S1164
