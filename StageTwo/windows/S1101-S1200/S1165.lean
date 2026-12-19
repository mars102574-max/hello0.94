import Direct300.Schedule

namespace Direct300.S1165

def slice : Slice := ⟨4395990403, 4399578936, 13549355113, 13560987083, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224284 := by decide +kernel

def plan : Schedule 4395990403 4399578936 13549355113 13560987083 :=
  .leaf slice bounds.1

end Direct300.S1165
