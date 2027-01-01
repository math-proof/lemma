/*
 * Clash Verge Rev Global Extend Script
 *
 * Matched apps and domains use DIRECT, saving proxy quota while still using
 * ISP data. Other traffic follows the original profile rules.
 *
 * After reinstalling Clash Verge Rev:
 * 1. Import your subscription separately. This file contains no subscription credentials.
 * 2. Select Rule mode and open Profiles → Global Extend Script.
 *    Global Extend Config is for YAML.
 * 3. Replace the default editor contents with this entire file and click Save.
 * 4. Check that the DIRECT entries appear at the top of Rules and that new
 *    matching connections show DIRECT in Connections.
 */

function main(config, profileName) {
  const directRules = [
    // TRAE
    "PROCESS-NAME,TRAE CN.exe,DIRECT",
    "DOMAIN-SUFFIX,trae.cn,DIRECT",
    "DOMAIN-SUFFIX,mchost.guru,DIRECT",
    "DOMAIN-SUFFIX,zijieapi.com,DIRECT",

    // Qoder
    "PROCESS-NAME,Qoder CN.exe,DIRECT",
    "DOMAIN-SUFFIX,qoder.com,DIRECT",
    "DOMAIN-SUFFIX,qoder.com.cn,DIRECT",
    "DOMAIN-SUFFIX,qoder.cn,DIRECT",

    // CodeBuddy
    "PROCESS-NAME,CodeBuddy CN.exe,DIRECT",
    "DOMAIN-SUFFIX,copilot.tencent.com,DIRECT",
    "DOMAIN-SUFFIX,copilot-invite.tencent.com,DIRECT",
    "DOMAIN-SUFFIX,copilot.qq.com,DIRECT",
    "DOMAIN-SUFFIX,codebuddy.cn,DIRECT",
    "DOMAIN-SUFFIX,workbuddy.cn,DIRECT",
    "DOMAIN-SUFFIX,tencentbuddy.com,DIRECT",
    "DOMAIN-SUFFIX,myqcloud.com,DIRECT",

    // WeChat
    "PROCESS-NAME,Weixin.exe,DIRECT",
    "PROCESS-NAME,WeChat.exe,DIRECT",
    "PROCESS-NAME,WeChatAppEx.exe,DIRECT",
    "DOMAIN-SUFFIX,weixin.qq.com,DIRECT",
    "DOMAIN-SUFFIX,wechat.com,DIRECT",
    "DOMAIN-SUFFIX,weixin.com,DIRECT",
    "DOMAIN-SUFFIX,qpic.cn,DIRECT",
    "DOMAIN-SUFFIX,qlogo.cn,DIRECT",

    // Baidu
    "DOMAIN-SUFFIX,baidu.com,DIRECT",
    "DOMAIN-SUFFIX,bdstatic.com,DIRECT",
    "DOMAIN-SUFFIX,bdimg.com,DIRECT",
    "DOMAIN-SUFFIX,baidubce.com,DIRECT",

    // Zhihu
    "DOMAIN-SUFFIX,zhihu.com,DIRECT",
    "DOMAIN-SUFFIX,zhimg.com,DIRECT",

    // Doubao
    "DOMAIN-SUFFIX,doubao.com,DIRECT",

    // DeepSeek
    "DOMAIN-SUFFIX,deepseek.com,DIRECT",

    // Kimi
    "DOMAIN-SUFFIX,kimi.com,DIRECT",
  ];

  config.rules = directRules.concat(config.rules || []);
  return config;
}
