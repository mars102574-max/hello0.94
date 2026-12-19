import windows.«S7101-S7200».S7101
import windows.«S7101-S7200».S7102
import windows.«S7101-S7200».S7103
import windows.«S7101-S7200».S7104
import windows.«S7101-S7200».S7105
import windows.«S7101-S7200».S7106
import windows.«S7101-S7200».S7107
import windows.«S7101-S7200».S7108
import windows.«S7101-S7200».S7109
import windows.«S7101-S7200».S7110
import windows.«S7101-S7200».S7111
import windows.«S7101-S7200».S7112
import windows.«S7101-S7200».S7113
import windows.«S7101-S7200».S7114
import windows.«S7101-S7200».S7115
import windows.«S7101-S7200».S7116
import windows.«S7101-S7200».S7117
import windows.«S7101-S7200».S7118
import windows.«S7101-S7200».S7119
import windows.«S7101-S7200».S7120
import windows.«S7101-S7200».S7121
import windows.«S7101-S7200».S7122
import windows.«S7101-S7200».S7123
import windows.«S7101-S7200».S7124
import windows.«S7101-S7200».S7125
import windows.«S7101-S7200».S7126
import windows.«S7101-S7200».S7127
import windows.«S7101-S7200».S7128
import windows.«S7101-S7200».S7129
import windows.«S7101-S7200».S7130
import windows.«S7101-S7200».S7131
import windows.«S7101-S7200».S7132
import windows.«S7101-S7200».S7133
import windows.«S7101-S7200».S7134
import windows.«S7101-S7200».S7135
import windows.«S7101-S7200».S7136
import windows.«S7101-S7200».S7137
import windows.«S7101-S7200».S7138
import windows.«S7101-S7200».S7139
import windows.«S7101-S7200».S7140
import windows.«S7101-S7200».S7141
import windows.«S7101-S7200».S7142
import windows.«S7101-S7200».S7143
import windows.«S7101-S7200».S7144
import windows.«S7101-S7200».S7145
import windows.«S7101-S7200».S7146
import windows.«S7101-S7200».S7147
import windows.«S7101-S7200».S7148
import windows.«S7101-S7200».S7149
import windows.«S7101-S7200».S7150
import windows.«S7101-S7200».S7151
import windows.«S7101-S7200».S7152
import windows.«S7101-S7200».S7153
import windows.«S7101-S7200».S7154
import windows.«S7101-S7200».S7155
import windows.«S7101-S7200».S7156
import windows.«S7101-S7200».S7157
import windows.«S7101-S7200».S7158
import windows.«S7101-S7200».S7159
import windows.«S7101-S7200».S7160
import windows.«S7101-S7200».S7161
import windows.«S7101-S7200».S7162
import windows.«S7101-S7200».S7163
import windows.«S7101-S7200».S7164
import windows.«S7101-S7200».S7165
import windows.«S7101-S7200».S7166
import windows.«S7101-S7200».S7167
import windows.«S7101-S7200».S7168
import windows.«S7101-S7200».S7169
import windows.«S7101-S7200».S7170
import windows.«S7101-S7200».S7171
import windows.«S7101-S7200».S7172
import windows.«S7101-S7200».S7173
import windows.«S7101-S7200».S7174
import windows.«S7101-S7200».S7175
import windows.«S7101-S7200».S7176
import windows.«S7101-S7200».S7177
import windows.«S7101-S7200».S7178
import windows.«S7101-S7200».S7179
import windows.«S7101-S7200».S7180
import windows.«S7101-S7200».S7181
import windows.«S7101-S7200».S7182
import windows.«S7101-S7200».S7183
import windows.«S7101-S7200».S7184
import windows.«S7101-S7200».S7185
import windows.«S7101-S7200».S7186
import windows.«S7101-S7200».S7187
import windows.«S7101-S7200».S7188
import windows.«S7101-S7200».S7189
import windows.«S7101-S7200».S7190
import windows.«S7101-S7200».S7191
import windows.«S7101-S7200».S7192
import windows.«S7101-S7200».S7193
import windows.«S7101-S7200».S7194
import windows.«S7101-S7200».S7195
import windows.«S7101-S7200».S7196
import windows.«S7101-S7200».S7197
import windows.«S7101-S7200».S7198
import windows.«S7101-S7200».S7199
import windows.«S7101-S7200».S7200

namespace Direct300.G72

def b19 : Schedule 24630250727 24961355485 82670859063 83835254005 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7101.plan
              (.join S7102.plan S7103.plan))
            (.join
              S7104.plan
              (.join S7105.plan S7106.plan)))
          (.join
            (.join
              S7107.plan
              (.join S7108.plan S7109.plan))
            (.join
              S7110.plan
              (.join S7111.plan S7112.plan))))
        (.join
          (.join
            (.join
              S7113.plan
              (.join S7114.plan S7115.plan))
            (.join
              S7116.plan
              (.join S7117.plan S7118.plan)))
          (.join
            (.join
              S7119.plan
              (.join S7120.plan S7121.plan))
            (.join
              (.join S7122.plan S7123.plan)
              (.join S7124.plan S7125.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7126.plan
              (.join S7127.plan S7128.plan))
            (.join
              S7129.plan
              (.join S7130.plan S7131.plan)))
          (.join
            (.join
              S7132.plan
              (.join S7133.plan S7134.plan))
            (.join
              S7135.plan
              (.join S7136.plan S7137.plan))))
        (.join
          (.join
            (.join
              S7138.plan
              (.join S7139.plan S7140.plan))
            (.join
              S7141.plan
              (.join S7142.plan S7143.plan)))
          (.join
            (.join
              S7144.plan
              (.join S7145.plan S7146.plan))
            (.join
              (.join S7147.plan S7148.plan)
              (.join S7149.plan S7150.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7151.plan
              (.join S7152.plan S7153.plan))
            (.join
              S7154.plan
              (.join S7155.plan S7156.plan)))
          (.join
            (.join
              S7157.plan
              (.join S7158.plan S7159.plan))
            (.join
              S7160.plan
              (.join S7161.plan S7162.plan))))
        (.join
          (.join
            (.join
              S7163.plan
              (.join S7164.plan S7165.plan))
            (.join
              S7166.plan
              (.join S7167.plan S7168.plan)))
          (.join
            (.join
              S7169.plan
              (.join S7170.plan S7171.plan))
            (.join
              (.join S7172.plan S7173.plan)
              (.join S7174.plan S7175.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7176.plan
              (.join S7177.plan S7178.plan))
            (.join
              S7179.plan
              (.join S7180.plan S7181.plan)))
          (.join
            (.join
              S7182.plan
              (.join S7183.plan S7184.plan))
            (.join
              S7185.plan
              (.join S7186.plan S7187.plan))))
        (.join
          (.join
            (.join
              S7188.plan
              (.join S7189.plan S7190.plan))
            (.join
              S7191.plan
              (.join S7192.plan S7193.plan)))
          (.join
            (.join
              S7194.plan
              (.join S7195.plan S7196.plan))
            (.join
              (.join S7197.plan S7198.plan)
              (.join S7199.plan S7200.plan)))))))

end Direct300.G72
